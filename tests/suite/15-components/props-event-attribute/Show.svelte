<script>
	let { onclick, ...rest } = $props();
</script>

<button onclick={() => onclick('from child')}>{typeof onclick} {Object.keys(rest).join(',')}</button>
