<script>
	import A from './A.svelte';
	export let path = 'none';
	let i = 0;
	function getComponent(p) {
		console.log('get ' + p);
		return p === 'a' ? A : null;
	}
</script>

<svelte:component this={getComponent(path)} />
<button class="i" on:click={() => (i += 1)}>{i}</button>
<button class="p" on:click={() => (path = 'a')}>a</button>
