<script>
	let { x } = $props();
</script>

<button aria-hidden="false"></button>
<button aria-hidden></button>
<button inert={x}></button>
<a href="/" aria-hidden="TRUE"></a>
<button inert="false"></button>
