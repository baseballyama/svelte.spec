<script>
	import { a } from './Child.svelte';
	let n = $state.raw('1');
	export function set(next) {
		({ n } = next);
	}
</script>

{#snippet b()}<b>importer</b>{/snippet}
{@render a(n)}{@render b()}
