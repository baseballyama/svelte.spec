<script>
	let { v } = $props();
</script>

<div><style media={v}>a > b::before { content: "<&\"'"; } /* &amp; */</style><script type="x/y">if (a < b && c > d) { '&lt;'; `<p>${1}</p>` }</script></div>{#if v}<script>1 && 2 <3</script>{/if}
