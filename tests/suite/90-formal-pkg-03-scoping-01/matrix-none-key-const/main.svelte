<i>{typeof b}</i>
{#key typeof b}
	{@const b = 'inner'}
	<p title={typeof b}>{typeof b}</p>
{/key}
<i>{typeof b}</i>
