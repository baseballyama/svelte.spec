<script>
	import Argument from './Argument.svelte';
	import Part from './Part.svelte';
</script>

<p>Argument: <svelte:boundary><Argument />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
<p>Part: <svelte:boundary><Part />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
