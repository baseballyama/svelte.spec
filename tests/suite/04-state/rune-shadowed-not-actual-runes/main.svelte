<svelte:options runes />

<script>
	import { state, effect } from './store.js';

	let foo = $state(0);

	$effect(() => {
		throw new Error('should not be called');
	});

	function bar($derived, $effect) {
		const x = $derived(foo + 1);
		$effect(() => {
			throw new Error('should not be called');
		});

		return {
			get x() {
				return x + $derived(0);
			},
			get y() {
				return $effect(() => {
					throw new Error('should not be called');
				});
			}
		};
	}

	const baz = bar($state, $effect);
</script>

<p>{foo} {baz.x} {baz.y}</p>
<button onclick={() => (foo = 5)}>not reactive</button>
