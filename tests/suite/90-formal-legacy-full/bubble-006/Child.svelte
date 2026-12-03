<script>
	import { createBubbler } from 'svelte/legacy';
	const bubble = createBubbler();
	export function probe(e) {
		return bubble('x')(e);
	}
</script>

<p>child</p>
