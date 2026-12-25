<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';
</script>

<button onclick={(e) => mount(Child, { target: e.target.nextElementSibling })}>mount</button><div></div>
