<script>
	import Child from './Child.svelte';
	let k = $state(false);
</script>

<button onclick={() => (k = true)}>k</button>
<p class="own" class:k>own</p>
<Child />

<style>
:root p { color: red; }
:root:has(.k) { --flag: yes; }
</style>
