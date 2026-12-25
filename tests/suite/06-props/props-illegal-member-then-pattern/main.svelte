<script>
	let props = $props();
</script>

{#await 1 then { a = props.$$x }}<p>{a}</p>{/await}
