<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
	let a = $state('a');
</script>

<Child>{#snippet children(props, second)}<i>{a}{props.v}{props.name}{props.none}{#if second}second{/if}</i>{/snippet}{#snippet item({ v, o: [x, y], ...rest })}<b>{a}{v}{x}{y}{rest.w}{rest.v}</b>{/snippet}</Child><button onclick={() => { a = 'A' }}>x</button>
