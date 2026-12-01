<script>
	export let a = 1;
</script>

<button onclick={async () => { a = await Promise.resolve(2); }}>{a}</button>
