<script>
	let { label, onremove } = $props();
</script>

<li>{label} <button onclick={onremove}>x</button></li>
