<script>
	import Outer from './Outer.svelte';
</script>

<Outer><p class="x bar">a</p></Outer>

<style>
	.zzz {
		:global(.x) {
			&.bar { color: red; }
		}
	}
</style>
