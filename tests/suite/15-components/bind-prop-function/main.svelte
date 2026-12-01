<script>
	import Input from './Input.svelte';
	let stored = $state(5);
</script>

<Input bind:value={() => stored * 2, (v) => { console.log('set', v); stored = v / 2; }} />
<p>{stored}</p>
