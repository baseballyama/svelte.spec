<script>
	import { a } from './Child.svelte';
	let xs = $state.raw([1, 2]);
	export function set(next) {
		({ xs } = next);
	}
</script>

{#each xs as x}{@render a(x)}{/each}
