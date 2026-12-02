<script>
	function client() {
		return $effect.tracking();
	}
</script>

<p>{#if !client()}<b>server</b>{:else if false}<i>never</i>{:else if client()}<u>client</u>{/if}</p>
<p>{#if client()}<b>client only</b>{/if}</p>
<p>{#if !client()}<b>server only</b>{/if}</p>
