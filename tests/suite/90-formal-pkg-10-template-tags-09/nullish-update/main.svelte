<script>
	import ToNull from './ToNull.svelte';
	import ToUndefined from './ToUndefined.svelte';
	import WithDefault from './WithDefault.svelte';
</script>

<p>ToNull: <svelte:boundary><ToNull />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>ToUndefined: <svelte:boundary><ToUndefined />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>WithDefault: <svelte:boundary><WithDefault />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
