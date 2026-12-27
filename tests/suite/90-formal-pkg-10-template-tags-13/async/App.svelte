<script>
	import { v } from './values.svelte.js';

	const plain = '<tr><td>1</td></tr>';
	const later = await Promise.resolve('<tr><td>1</td></tr>');
</script>

<table>{@html await v.a}</table><table>{@html later}</table><table>{@html [0].map(() => later)[0]}</table><table>{@html v.a}</table><table>{@html (async () => await v.a, v.a)}</table><table>{@html plain}</table>{#if v.on}{@const d = v.a}{@const c = await v.a}<table>{@html c}</table><table>{@html d}</table>{/if}
