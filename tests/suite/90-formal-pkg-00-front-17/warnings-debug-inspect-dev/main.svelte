<script>
	import { mount, flushSync } from 'svelte';
	import Debug from './Debug.svelte';

	const o = $state({ a: 1 });
	let n = $state(1);
	let inspections = 0;

	export function all() {
		const results = [];
		for (const fails of [false, true]) {
			try {
				mount(Debug, { target: document.createElement('div'), props: { fails } });
				results.push('mounted');
			} catch (e) {
				results.push(e.message.split('\n')[0]);
			}
		}
		$effect.root(() => {
			$inspect(o, () => {}).with(() => inspections++);
		})();
		let read, value;
		$effect.root(() => {
			const d = $derived(n * 2);
			read = () => d;
			read();
		})();
		const root = $effect.root(() => {
			$effect(() => () => (value = read()));
		});
		flushSync();
		n = 2;
		root();
		return [...results, value];
	}
	export const count = () => inspections;
</script>
