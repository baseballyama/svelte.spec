<script>
	import C from './C.svelte';
	import { widget } from './widget.js';
	let { s = 1 } = $props();
</script>

<!-- svelte-ignore attribute_avoid_is, attribute_invalid_property_name, element_invalid_self_closing_tag, attribute_illegal_colon, component_name_lowercase -->
<div><p is="x-a" className="a" a:b="c" /><widget></widget><C a="{s}" /></div>
<p is="x-a" className="a" a:b="{s}" />
