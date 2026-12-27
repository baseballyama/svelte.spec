<svelte:options runes={false} customRenderer="./z.js" />
<script>
	import Mid_4 from './Mid_4.svelte';
	let n = 'outer';
	export function unused() {
		n = '';
	}
</script>
<Mid_4><o>{n}</o><slot></slot></Mid_4>
