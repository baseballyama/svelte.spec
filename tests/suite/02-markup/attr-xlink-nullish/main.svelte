<script>
	let h = $state('#a');
</script>

<button onclick={() => (h = null)}>go</button>
<svg><use xlink:href={h}></use><use xlink:href={undefined}></use></svg>
