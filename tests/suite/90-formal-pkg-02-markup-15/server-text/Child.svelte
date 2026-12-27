<script>
	let { v, w } = $props();
</script>

a&amp;b {v} &lt;{w}> {v}<p>{w}</p>{#if v}{v}{w}{:else}else {v}{/if}<b></b>{v}
