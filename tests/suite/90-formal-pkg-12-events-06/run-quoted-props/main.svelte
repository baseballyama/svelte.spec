<script>
	import Use from './Use.svelte';
</script>

<Use onclick='{() => { console.log("passed"); }}' onping='{() => { console.log("rest ping"); }}' onfoo='{() => { console.log("rest foo"); }}' />
