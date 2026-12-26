<script>
	let { s = 1 } = $props();
</script>

<a href="/">{#if s}<b><a href="/x">x</a></b>{/if}</a>
<p><span>{#key s}<p></p>{/key}</span></p>
