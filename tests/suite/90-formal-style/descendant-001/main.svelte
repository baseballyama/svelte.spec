<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p class="c a">{#if on}{#if on}<span>t</span><b class="b" id="x">t</b>{:else}<em>t</em>{/if}<span><b>t</b><svelte:element this={'b'} class="b">t</svelte:element><b class="a">t</b></span>{:else}<b class="a" id="y">t</b>{/if}</p><i class="probe"></i>

<style>
	section.b > .c {
		border-top-style: dotted;
	}
	.a .c > * {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
