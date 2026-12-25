<div data-n="x" onclick={() => console.log('x')}>
	<div data-n="y" onclick={(e) => { console.log('y'); e.stopPropagation(); }}>y</div>
</div>
