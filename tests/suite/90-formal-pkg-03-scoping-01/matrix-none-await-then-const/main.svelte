{#await typeof b then outer}
	{@const b = 'inner'}
	<i>{outer}</i><i>{typeof b}</i>
{/await}
<i>{typeof b}</i>
