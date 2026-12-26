<script>
	let { v, w } = $props();
</script>

<p>a{v}b{w} &lt;c&gt;</p><p>[{v}]</p><p>{w ?? 'none'}{v}</p><p>{v}{w}</p>
