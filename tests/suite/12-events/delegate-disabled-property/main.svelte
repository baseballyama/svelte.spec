<script>
	function disable(node) {
		node.disabled = true;
	}
	let off = $state(false);
</script>

<div class="expando" use:disable onclick={() => console.log('expando div')}>
	<span class="s1">x</span>
</div>
<fieldset disabled onclick={() => console.log('fieldset')}>
	<span class="s2">y</span>
</fieldset>
<button disabled={off} onclick={() => console.log('button')}><span class="s3">z</span></button>
<button class="toggle" onclick={() => (off = !off)}>toggle</button>
