<svelte:options runes={false} />
<script>
	import Mid_2 from './Mid_2.svelte';
	let n = 'outer';
	export function unused() {
		n = '';
	}
</script>
<Mid_2><o>{n}</o><slot></slot></Mid_2>
