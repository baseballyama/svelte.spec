<script>
	let on = $state(true);
	let off = $state(false);
</script>

<section class="b">t</section>{#if on}<section class="b">t<b class="b">t</b>{#if on}t<div>t</div>{:else}tt{/if}</section>{/if}<i class="probe"></i>

<style>
	section + section {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
