<div>
	{#snippet b()}<b>s</b>{/snippet}
	<i>{typeof b}</i>{#if true}<i>{typeof b}</i>{/if}{@render b()}
</div>
<i>{typeof b}</i>
