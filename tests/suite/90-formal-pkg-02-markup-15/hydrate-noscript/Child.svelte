<script>
	let { v, c, o, act } = $props();
</script>

<p title={v} use:act>{v}</p><noscript title={v} data-s="s" use:act><b title={v} use:act>{v}</b>{#if c}<i>yes</i>{:else}<u></u>no{/if}</noscript><p title={v}>{v}</p><div><nOSCRIPT id={v}></nOSCRIPT><noscript
{...o}>{@html v}</noscript>{v}<em title={v} use:act></em></div>
