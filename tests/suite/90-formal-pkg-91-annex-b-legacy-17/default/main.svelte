<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
	import Box from './Box.svelte';
	let v = $state('parent');
</script>

<Child let:v let:w>{v}{w}<b title={v}>{#if w}{v}{/if}</b>{#each [1, 2] as i}<i>{v}{i}</i>{/each}<Box label={v}>{v}</Box><svelte:fragment slot="x">{v}</svelte:fragment></Child><button onclick={() => { v = 'changed' }}>x</button>
