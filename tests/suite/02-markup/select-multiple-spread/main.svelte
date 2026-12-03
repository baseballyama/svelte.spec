<script>
	import Select from './select.svelte';

	export let attrs = { value: ['1'] };
</script>

<button on:click={() => (attrs = { value: ['2'] })}>b</button>
<button on:click={() => (attrs = { value: ['1', '2'] })}>c</button>
<Select {attrs} />
