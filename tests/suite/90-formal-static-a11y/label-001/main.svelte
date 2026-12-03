<script>
	export let x;
</script>

<label><slot></slot></label>
<label><span><slot name="s"></slot></span></label>
<label><template shadowrootmode="open"><slot></slot></template></label>
{x}
