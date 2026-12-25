<script>
	import C1 from "./C1.svelte";
	import C2 from "./C2.svelte";
	import C5 from "./C5.svelte";
	import { marks } from './marks.js';
	const returned = marks();
	$effect(() => console.log(returned, marks().filter((m) => !returned.includes(m))));
</script>
<div>main</div><C1 /><C2 /><C5 />
