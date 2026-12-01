<script>
	import './define.js';
	let count = $state(0);
</script>

<ce-t-data-update foo={count}></ce-t-data-update>
<button onclick={() => count++}>inc</button>
