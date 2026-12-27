<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import Mid_1 from './Mid_1.svelte';
	let n = 'outer';
	export function unused() {
		n = '';
	}
</script>
<Mid_1><o>{n}</o><slot></slot></Mid_1>
