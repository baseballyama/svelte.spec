<script>
	import { getAbortSignal, flushSync } from 'svelte';

	let log = $state('');
	let bad = $state('');
	let none = $state();
	let n = $state(1);

	export function all() {
		let live, aborted, first, throws, signal;
		const keep = $effect.root(() => {
			const a = $derived(n * 2);
			const b = $derived.by(() => {
				signal = getAbortSignal();
				return n * 3;
			});
			const inner = $derived.by(() => {
				if (n > 1) throw new Error('inner');
				return n;
			});
			$effect.root(() => {
				const outer = $derived(inner);
				throws = () => outer;
				throws();
			})();
			live = () => a;
			aborted = () => b;
			live();
		});
		$effect.root(() => {
			const c = $derived(n * 4);
			first = () => c;
		})();
		const reader = $effect.root(() => {
			$effect(() => {
				aborted();
			});
		});
		flushSync();
		reader();
		const before = [signal.aborted, aborted(), first()];
		n = 2;
		const after = [live()];
		try {
			throws();
		} catch (e) {
			after.push(e instanceof Error);
		}
		keep();
		return [...before, ...after];
	}
</script>

<button onclick={(bad = undefined)}>{bad}</button>
<button onclick={() => (log += 'x')}>{log}</button>
<button onclick={none}>none</button>
