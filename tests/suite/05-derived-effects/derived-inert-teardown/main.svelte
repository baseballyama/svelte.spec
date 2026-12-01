<script>
	import Child from './Child.svelte';
	let show = $state(true);
	let box = $state({ v: 0 });
	const api = {};
</script>

<button onclick={() => (show = false)}>hide</button>
<button onclick={() => box.v++}>inc</button>
<button onclick={() => console.log('read ' + api.read())}>read</button>
<button onclick={() => api.destroy()}>destroy</button>
{#if show}<Child {box} {api} />{/if}
