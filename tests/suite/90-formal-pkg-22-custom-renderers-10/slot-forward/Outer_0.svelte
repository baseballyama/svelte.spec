<svelte:options runes={false} />
<script>
	import Mid_0 from './Mid_0.svelte';
	let n = 'outer';
	export function unused() {
		n = '';
	}
</script>
<Mid_0><o>{n}</o><slot></slot></Mid_0>
