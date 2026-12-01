<script>
	const obj = { a: 1 };
	const items = $state([obj, 1]);
</script>

<button onclick={() => console.log(items.indexOf(obj, 1))}>indexOf</button>
<button onclick={() => console.log(items.includes(obj, 1))}>includes</button>
<button onclick={() => console.log(items.lastIndexOf(obj, 0))}>lastIndexOf</button>
