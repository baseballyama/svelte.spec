<div data-n="x" ondblclick={() => console.log('x dblclick')}>
	<div data-n="y" ondblclick={(e) => { console.log('y dblclick'); e.stopPropagation(); }}>
		<div data-n="z" ondblclick={() => console.log('z dblclick')}>z</div>
	</div>
</div>
