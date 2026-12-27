<script>
	import { v } from './values.svelte.js';
	import Option from './Option.svelte';
</script>

<math>{@html v.a}<mrow>{@html v.a}</mrow>{#if v.on}{@html v.a}{/if}<mfrac>{@html v.a}<mi>y</mi></mfrac><Option /></math>{@html v.a}
