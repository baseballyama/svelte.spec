<!-- svelte-ignore hydration_html_changed -->
<div>{@html $effect.tracking() ? '<b>client</b>' : '<i>server</i>'}</div>
