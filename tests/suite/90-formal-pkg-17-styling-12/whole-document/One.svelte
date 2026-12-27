<script>
	let { on } = $props();
</script>

<p>one</p><div>{#if on}<style>p { color: rgb(1, 2, 3); } b { color: rgb(4, 5, 6); }</style>{/if}</div>
