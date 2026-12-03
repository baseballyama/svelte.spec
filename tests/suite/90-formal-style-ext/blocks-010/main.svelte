<script>
	let on = $state(true);
	let off = $state(false);
</script>

<section class="a"><section>{#if on}t<span class="b">t</span>{:else}<p>t</p><p>t</p>{/if}{#if on}t{:else}<p class="b">t</p><div>t</div>{/if}</section><div>t<p class="b">t</p><b class="a">t</b></div>{#if off}{#if on}<span>t</span>t{/if}{/if}</section>{#if off}<span>t</span>t{/if}<i class="probe"></i>

<style>
	section + .b ~ .a {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
