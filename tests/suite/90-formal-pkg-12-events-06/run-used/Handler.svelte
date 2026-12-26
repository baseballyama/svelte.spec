<script>
	let { onclick, onping } = $props();
</script>

<div id="b" onclick={() => { console.log("own"); if (typeof onclick === 'function') onclick(); if (typeof onping === 'function') onping(); }}></div>
