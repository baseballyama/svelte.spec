<script>
	let on = $state(true);
	let off = $state(false);
</script>

t{#if off}{#if off}{#if on}t<div>t</div>{/if}t{:else}<div class="a">t</div>{#if on}<span>t</span>{:else}t<span>t</span>{/if}{/if}{/if}<i class="probe"></i>

<style>
	span {
		~ .a {
			border-top-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
