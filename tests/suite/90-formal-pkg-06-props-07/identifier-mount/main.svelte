<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';
	const o = {"b":1,"a":null};
</script>

<button onclick={(e) => mount(Child, { target: e.target.nextElementSibling, props: o })}>mount</button><div></div>
