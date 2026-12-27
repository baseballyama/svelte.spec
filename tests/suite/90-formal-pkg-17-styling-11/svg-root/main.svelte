<script>
	import Dot from './Dot.svelte';
	import Mixed from './Mixed.svelte';
	let v = $state.raw(1);
	const steps = [
		() => {},
		() => { v = null; }
	];
	export function step(k) {
		steps[k]();
	}
</script>
<svg><Dot --a="1" /></svg><Dot --b={v} /><Mixed />
