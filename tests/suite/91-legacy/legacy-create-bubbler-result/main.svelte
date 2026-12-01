<script>
	import Child from './Child.svelte';
</script>

<Child
	on:b={function (e) {
		console.log('this', this?.tag);
		e.preventDefault();
	}}
/>
