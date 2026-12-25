<div data-n="a" onclick={() => console.log('a')}>
	<div data-n="b" onclick={(e) => { console.log('b'); e.stopPropagation(); }}>
		<div data-n="c" onclick={() => console.log('c')}>c</div>
	</div>
</div>
