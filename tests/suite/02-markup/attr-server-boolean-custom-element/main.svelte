<script>
	let { off = false } = $props();
</script>

<x-a disabled={off} data-a={off}></x-a><x-a disabled={!off}></x-a>
