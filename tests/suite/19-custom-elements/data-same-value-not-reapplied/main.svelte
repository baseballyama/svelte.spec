<script>
	import './define.js';
	let a = $state(1);
</script>

<ce-t-same-value foo={a % 2}></ce-t-same-value>
<button onclick={() => (a += 2)}>add</button>
<button onclick={() => (a += 1)}>flip</button>
