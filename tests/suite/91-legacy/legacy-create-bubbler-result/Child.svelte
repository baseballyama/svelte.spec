<svelte:options runes />
<script>
	import { createBubbler } from 'svelte/legacy';
	const bubble = createBubbler();
	export const tag = 'child';
	function go() {
		const a = bubble('a');
		const b = bubble('b');
		const e1 = new Event('a', { cancelable: true });
		e1.preventDefault();
		console.log('no listener', a(e1));
		const e2 = new Event('b', { cancelable: true });
		console.log('listener', b(e2));
	}
</script>

<button onclick={go}>x</button>
