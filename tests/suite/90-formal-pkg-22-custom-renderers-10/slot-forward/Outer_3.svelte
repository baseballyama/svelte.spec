<svelte:options runes={false} customRenderer="./z.js" />
<script>
	import Mid_3 from './Mid_3.svelte';
	let n = 'outer';
	export function unused() {
		n = '';
	}
</script>
<Mid_3><o>{n}</o><slot></slot></Mid_3>
