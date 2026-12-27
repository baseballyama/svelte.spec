<script>
	import { v } from './values.svelte.js';
</script>

<!-- svelte-ignore state_referenced_locally hydration_html_changed --><p>{@html v.a}</p>
<!-- svelte-ignore state_referenced_locally, hydration_html_changed (why) --><i>{@html v.a}</i>
<!-- svelte-ignore hydration-html-changed --><b>{@html v.a}</b>
<!-- svelte-ignore hydration_html_changed --><!-- c -->text {@html v.a}<u>{@html v.a}</u>
<!-- svelte-ignore hydration_html_changed --><hr /><em>{@html v.a}</em>
